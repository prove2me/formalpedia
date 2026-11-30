-- Prove2me | solution 1 for GlobalTheory.ThA.FrobNorm.gN_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:28:50.341924+00:00
-- url     : https://prove2.me/submissions/3b3d01b4-29fe-40e1-8016-463cc5589553

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Theorems.hex_05.hex_95.Thm_GlobalTheory_ThA_FrobNorm_gN_unitary_mul
import Theorems.hex_ef.hex_8c.Thm_GlobalTheory_ThA_FrobNorm_gN_conjTranspose
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_ThA_FrobNorm_gN_mul_unitary
import Theorems.hex_3b.hex_ef.Thm_GlobalTheory_ThA_FrobNorm_inv_eq
import Theorems.hex_ba.hex_ec.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_herm
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}
namespace GlobalTheory.ThA.FrobNorm
theorem _root_.solution {g : B.Mat k r} (hg : g ∈ B.GV k r) : B.gN g⁻¹ = B.gN g := by
  have h1 : (Hpk k r)ᴴ * Hpk k r = 1 := by rw [GBasic.Hpk_herm, GBasic.Hpk_sq]
  have h2 : Hpk k r * (Hpk k r)ᴴ = 1 := by rw [GBasic.Hpk_herm, GBasic.Hpk_sq]
  rw [inv_eq hg, gN_mul_unitary _ h2, gN_unitary_mul _ h1, gN_conjTranspose]
end GlobalTheory.ThA.FrobNorm
