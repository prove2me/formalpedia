-- Prove2me | solution 1 for P2M_Formalism_IndefR_TopMult_comm_GinfC_GfC__0d3615197af2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:00.908975+00:00
-- url     : https://prove2.me/submissions/4a66bc68-a40d-43a4-bd7c-ae43744701ae

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_26.hex_cb.Thm_P2M_Formalism_IndefR_TopMult_psiT_of_mem_GfC__b5bb1d41aa9f
import Theorems.hex_64.hex_d8.Thm_Formalism_IndefR_Eqv_matA_inj
import Theorems.hex_ca.hex_2c.Thm_Formalism_IndefR_Eqv_matA_mul
import Theorems.hex_07.hex_de.Thm_Formalism_IndefR_Eqv_mem_GinfC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace Formalism.IndefR.TopMult
theorem _root_.solution : ∀ a ∈ GinfC V, ∀ b ∈ GfC V, a * b = b * a := by
  intro a ha b hb
  apply Eqv.matA_inj D V
  rw [Eqv.matA_mul, Eqv.matA_mul]
  apply Eqv.mat_ext D
  · intro τ
    rw [Matrix.map_mul, Matrix.map_mul, psiT_of_mem_GfC' hb τ, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.map_mul, (Eqv.mem_GinfC D V a).1 ha, Matrix.mul_one, Matrix.one_mul]
end Formalism.IndefR.TopMult
