-- Prove2me | solution 1 for GlobalTheory.Ord2.redL_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T10:14:28.639317+00:00
-- url     : https://prove2.me/submissions/8078c2dc-b34f-4914-97c9-77dc871efe9e

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2
theorem _root_.solution (c : Coef l) {x y : Qbar l} (hx : x ∈ c.O) (hy : y ∈ c.O) :
    redL c (x - y) = redL c x - redL c y := by
  rw [redL_of_mem c hx, redL_of_mem c hy, redL_of_mem c (c.O.sub_mem hx hy), ← map_sub]; rfl
end GlobalTheory.Ord2
