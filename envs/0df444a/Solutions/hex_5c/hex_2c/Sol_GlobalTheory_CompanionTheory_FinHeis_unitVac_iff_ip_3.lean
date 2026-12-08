-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.FinHeis.unitVac_iff_ip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:31.517898+00:00
-- url     : https://prove2.me/submissions/555dfc9e-610a-4f68-9581-e0a521b71aa7

import Mathlib
import Definitions.hex_ce.hex_81.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_LaEqSqrtSmulLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHeis
variable {X M : Type} [AddCommGroup X] [AddCommGroup M] [Module ℂ M] (S : Sys X M)
theorem solution (al : X → ℂ) (Γ : AddSubgroup X) (φ : M) :
    UnitVac S al Γ φ ↔ Law S al Γ φ ∧ ip S φ φ = 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold UnitVac; try unfold Law; first | tauto | simp_all | grind | aesop)
