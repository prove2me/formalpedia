-- Prove2me | solution 1 for GlobalTheory.UnitaryContainsType.exists_smallRep_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:24.43675+00:00
-- url     : https://prove2.me/submissions/b25894c9-6edc-4abe-9b1d-4597cd73a57d

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Theorems.hex_af.hex_db.Thm_GlobalTheory_UnitaryContainsType_exists_intertwining_of_minimal
import Theorems.hex_25.hex_7c.Thm_GlobalTheory_UnitaryContainsType_exists_minimal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryContainsType
theorem solution : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V),
    (∀ (l : Module.Dual ℂ V) (v : V), Continuous fun u => l (ρ u v)) →
    ∃ (lam : DomWeight n) (f : (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).IntertwiningMap ρ),
      f ≠ 0 := by
  intro n V _ _ _ _ ρ hc
  obtain ⟨S, hS0, hS, hmin⟩ := exists_minimal ρ
  exact exists_intertwining_of_minimal ρ hc S hS0 hS hmin
