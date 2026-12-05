-- Prove2me | solution 1 for GlobalTheory.ConjAvg.isHecke_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:44.922943+00:00
-- url     : https://prove2.me/submissions/df8b9d01-c7a9-4922-8b37-57ccf5406398

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_03.hex_a9.Thm_GlobalTheory_ConjAvg_isHecke_add
import Theorems.hex_0b.hex_41.Thm_GlobalTheory_ConjAvg_isHecke_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution {K' : Subgroup G} {ι : Type} (s : Finset ι) (φ : ι → G → ℂ) (hφ : ∀ i, IsHecke K' (φ i)) :
    IsHecke K' (∑ i ∈ s, φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isHecke_zero K'
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact isHecke_add (hφ a) ih
