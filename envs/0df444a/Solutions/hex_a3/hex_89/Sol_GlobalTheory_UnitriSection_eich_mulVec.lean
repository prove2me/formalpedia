-- Prove2me | solution 1 for GlobalTheory.UnitriSection.eich_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:36.290812+00:00
-- url     : https://prove2.me/submissions/a0fd6250-58fd-4571-8fa7-2c7e232db1aa

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_fd.hex_21.Thm_GlobalTheory_UnitriSection_row_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (u w : Fin n → A) (c : A) (x : Fin n → A) :
    eich s J u w c *ᵥ x = x + Formalism.UG.hform s J u x • w
      + (c * Formalism.UG.hform s J u x - Formalism.UG.hform s J w x) • u := by
  simp only [eich, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, sub_dotProduct,
    smul_dotProduct, row_dot, smul_eq_mul, op_smul_eq_smul]
end GlobalTheory.UnitriSection
