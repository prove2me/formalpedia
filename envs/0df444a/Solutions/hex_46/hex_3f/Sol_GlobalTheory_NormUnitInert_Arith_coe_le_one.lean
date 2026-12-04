-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.Arith.coe_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:19:44.558505+00:00
-- url     : https://prove2.me/submissions/b0454229-0dd8-4886-89ca-25bde9cc63a2

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem solution (I : Ideal (𝓞 K)) : coeSubmodule K I ≤ 1 := by
  rw [← coeSubmodule_top]; exact coeSubmodule_mono _ le_top
