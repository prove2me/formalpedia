-- Prove2me | solution 1 for GlobalTheory.Mem.exists_nat_bound_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:16:11.908659+00:00
-- url     : https://prove2.me/submissions/878d3a7b-7a72-4802-856e-dfffcdab32bb

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostCongruencePrimesStatement
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLargeStatement
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_13.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraWeightsStatement
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution {ι : Type} [Finite ι] (s : ι → ℝ) (c : ℕ) :
    ∃ a : ℕ, c < 4 * a ∧ ∀ i, s i ≤ 2 * (a : ℝ) := by
  obtain ⟨b, hb⟩ := (Set.finite_range s).bddAbove
  obtain ⟨a, ha⟩ := exists_nat_ge b
  refine ⟨a + c + 1, by omega, fun i => ?_⟩
  have h1 : s i ≤ b := hb ⟨i, rfl⟩
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast
  linarith
end GlobalTheory.Mem
