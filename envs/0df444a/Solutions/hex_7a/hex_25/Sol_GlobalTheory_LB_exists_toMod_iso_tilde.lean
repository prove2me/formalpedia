-- Prove2me | solution 1 for GlobalTheory.LB.exists_toMod_iso_tilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:38.453838+00:00
-- url     : https://prove2.me/submissions/1241039d-7ca7-4625-9473-ed834f716a62

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_d7.hex_21.Thm_GlobalTheory_invertible_of_ringEquiv
import Theorems.hex_2f.hex_4a.Thm_GlobalTheory_LB_exists_toMod_iso_of_invertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] {L M : LB (Sp R)}
namespace GlobalTheory.LB
theorem _root_.solution {S : CommRingCat.{0}} (N : ModuleCat.{0} S)
    [Module.Invertible S N] : ∃ L : LB (Spec S), L.IsLB ∧ Nonempty (toMod L ≅ tilde N) := by
  have : Module.Invertible S Γ(tilde N, ⊤) := .congr (tilde.isoTop N).toLinearEquiv
  have : Module.Invertible Γ(Spec S, ⊤) Γ(tilde N, ⊤) :=
    invertible_of_ringEquiv (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv
      (spec_smul_top (tilde N))
  exact exists_toMod_iso_of_invertible (tilde N)
end GlobalTheory.LB
