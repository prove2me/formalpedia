-- Prove2me | solution 1 for UpperTheory.V.Fb.glRel_genU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:32.274562+00:00
-- url     : https://prove2.me/submissions/df983030-7db1-4450-8396-1519874abef4

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_59.hex_60.Thm_UpperTheory_V_Fb_lieEq_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
private theorem ι_comm (X Y : Matrix (Fin a) (Fin a) (TR.Rinf E)) :
    UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL X)) * UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL Y)) -
      UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL Y)) * UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL X)) =
      UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL (X * Y))) -
        UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL (Y * X))) := by
  rw [← map_sub, ← map_sub, ← Ring.lie_def, ← LieHom.map_lie, ← lieEq_lie]
  rfl
end UpperTheory.V.Fb
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution (v : InfinitePlace E) : Formalism.REAL.GlRel (genU (a := a) v) := fun i j k l => by
  classical
  have h0 : TR.toL (0 : Matrix (Fin a) (Fin a) (TR.Rinf E)) = 0 := rfl
  unfold genU
  rw [ι_comm]
  congr 1
  · split_ifs with h
    · subst h; rw [Matrix.single_mul_single_same, ← Pi.single_mul, mul_one]
    · rw [Matrix.single_mul_single_of_ne (h := h), h0, map_zero, map_zero]
  · split_ifs with h
    · subst h; rw [Matrix.single_mul_single_same, ← Pi.single_mul, mul_one]
    · rw [Matrix.single_mul_single_of_ne (h := h), h0, map_zero, map_zero]
end UpperTheory.V.Fb
