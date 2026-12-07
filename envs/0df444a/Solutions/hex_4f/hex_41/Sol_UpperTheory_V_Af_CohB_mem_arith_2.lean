-- Prove2me | solution 2 for UpperTheory.V.Af.CohB.mem_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:44.580928+00:00
-- url     : https://prove2.me/submissions/1f3f3e2c-5a04-4f4a-804d-8adb0df3ea56

import Mathlib
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep CategoryTheory
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CohB
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
variable {F n}
theorem solution {g : GL (Fin n) (Af F)} {U : Subgroup (GL (Fin n) (Af F))} {γ : GL (Fin n) F} :
    γ ∈ arith g U ↔ g⁻¹ * ratAf F n γ * g ∈ U := by 
  exact Iff.rfl
