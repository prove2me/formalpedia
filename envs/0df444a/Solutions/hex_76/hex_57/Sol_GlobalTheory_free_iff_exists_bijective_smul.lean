-- Prove2me | solution 1 for GlobalTheory.free_iff_exists_bijective_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:50.694701+00:00
-- url     : https://prove2.me/submissions/739ff3df-81ed-4c5b-bf54-0535dcf5bebe

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid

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
namespace GlobalTheory
theorem _root_.solution {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Invertible A M] :
    Module.Free A M ↔ ∃ e : M, Function.Bijective fun a : A => a • e := by
  rw [Module.Invertible.free_iff_linearEquiv]
  refine ⟨fun ⟨φ⟩ => ⟨φ.symm 1, ?_⟩, fun ⟨e, he⟩ =>
    ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M e) he).symm⟩⟩
  have : (fun a : A => a • φ.symm 1) = φ.symm := funext fun a => by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [this]
  exact φ.symm.bijective
end GlobalTheory
