-- Prove2me | solution 1 for GlobalTheory.LB.existsUnique_gen_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:18.474702+00:00
-- url     : https://prove2.me/submissions/6e692e26-29d0-4caf-89ea-4faf8c5fd84b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_LB_genSec_injective
import Theorems.hex_f8.hex_3e.Thm_GlobalTheory_LB_exists_genSec_eq
import Theorems.hex_d1.hex_c4.Thm_GlobalTheory_LB_isUnit_homFun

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
variable {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ≅ toMod M) :
    ∃! w : LB.Gen (LB.div M L), ∃ hw : w.IsGen, isoOfGen hL hM w hw = φ := by
  obtain ⟨w, hw, e⟩ := exists_genSec_eq (secOfHom hL hM φ.hom)
    fun p => isUnit_homFun hL hM φ p.1 p.2
  refine ⟨w, ⟨hw, Iso.ext ?_⟩, ?_⟩
  · change homOfSec hL hM (DVR.genSec w hw) = _
    rw [e, homOfSec_secOfHom]
  · rintro w' ⟨hw', rfl⟩
    exact genSec_injective hw' hw ((secOfHom_homOfSec hL hM _).symm.trans e.symm)
end GlobalTheory.LB
