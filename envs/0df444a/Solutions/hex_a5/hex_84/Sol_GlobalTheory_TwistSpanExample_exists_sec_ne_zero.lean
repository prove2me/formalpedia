-- Prove2me | solution 1 for GlobalTheory.TwistSpanExample.exists_sec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:33.301719+00:00
-- url     : https://prove2.me/submissions/c350b160-8975-4984-9312-a7dd3b16a2c7

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_5c.hex_ea.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
import Theorems.hex_06.hex_b7.Thm_GlobalTheory_TwistSpanExample_span_any

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.TwistSpanExample
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) {k : ℕ}
theorem solution (hk : 1 ≤ k) (α : D.X) (R' : Type) [CommRing R'] [Nontrivial R'] (f : R →+* R') :
    ∃ s' : LB.Sec (LB.LinComb D.P.L
        (fun i => (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left ≫ DegPre.famφB D α i)
        (DegPre.famε k)), ∃ j, s'.f j ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := span_any D hk α
  have : Nontrivial Γ(Spec (CommRingCat.of R'), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R')).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let i₀ : Fin (k ^ D.P.g) := ⟨0, pow_pos hk _⟩
  by_contra h
  push Not at h
  have e := (hs R' f (pullSec D.P.L _ _ (s i₀) _)).unique (y₁ := fun _ => 1) (y₂ := fun _ => 0)
    (fun j => (h _ j).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h _ j)).symm)
    (fun j => (h _ j).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h _ j)).symm)
  exact one_ne_zero (congrFun e i₀)
