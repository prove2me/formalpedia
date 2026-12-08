-- Prove2me | solution 3 for UpperTheory.V.Af.CohB.mem_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:58.342049+00:00
-- url     : https://prove2.me/submissions/7928668e-9055-4bf1-bc92-b3646e23b5ab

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold arith; try unfold ratAf; first | tauto | simp_all | grind | aesop)
