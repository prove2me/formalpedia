-- Prove2me | solution 1 for GlobalTheory.KTypeExists.conj_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:31:22.891999+00:00
-- url     : https://prove2.me/submissions/5cbc389a-cc34-4963-9b70-519f10929d05

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_27.hex_d5.Thm_GlobalTheory_KTypeExists_single_comm
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.KTypeExists
theorem _root_.solution {a b : Fin n} (hab : ε a = ε b) :
    Jm ε * (Matrix.single a b (1 : ℂ))ᴴ * Jm ε = Matrix.single b a 1 := by
  rw [conjTranspose_single, star_one, ← single_comm hab.symm, Matrix.mul_assoc, Jm_mul_self, Matrix.mul_one]
end GlobalTheory.KTypeExists
