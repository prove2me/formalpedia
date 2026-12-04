-- Prove2me | solution 1 for GlobalTheory.KTypeExists.cpart_inK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:07.854501+00:00
-- url     : https://prove2.me/submissions/3d4946ff-7f1e-459d-968e-d2ca6770f90f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_27.hex_d5.Thm_GlobalTheory_KTypeExists_single_comm
import Theorems.hex_5b.hex_b2.Thm_GlobalTheory_KTypeExists_conj_single
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_4a.hex_a0.Thm_Formalism_REAL_cpartMem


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
    inK ε (cpart1 ε (Matrix.single a b 1)) ∧ inK ε (cpart2 ε (Matrix.single a b 1)) := by
  obtain ⟨h1, h2, -⟩ := cpartMem n ε (Matrix.single a b 1)
  refine ⟨⟨h1, ?_⟩, h2, ?_⟩
  · rw [cpart1, conj_single hab, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      single_comm hab, single_comm hab.symm]
  · rw [cpart2, conj_single hab, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      single_comm hab, single_comm hab.symm]
end GlobalTheory.KTypeExists
