-- Prove2me | solution 1 for GlobalTheory.StdReps.eventually_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:50.189604+00:00
-- url     : https://prove2.me/submissions/e0f4fe10-e994-49f5-b63d-89e2331436b3

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_32.hex_50.Thm_GlobalTheory_StdReps_intAt_of_abv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution {P : HeightOneSpectrum (𝓞 E)} {h : ℕ → Matrix (Fin n) (Fin n) E}
    (hh : ∀ i j, Tendsto (fun k => abv P (h k i j - (1 : Matrix (Fin n) (Fin n) E) i j)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ i j, IntAt P (h k i j) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  filter_upwards [(hh i j).eventually_le_const one_pos] with k hk
  have h1 : IntAt P ((1 : Matrix (Fin n) (Fin n) E) i j) := by
    rw [Matrix.one_apply]
    split_ifs
    · simpa using IntAt.coe P 1
    · simpa using IntAt.coe P 0
  simpa using (intAt_of_abv hk).add h1
