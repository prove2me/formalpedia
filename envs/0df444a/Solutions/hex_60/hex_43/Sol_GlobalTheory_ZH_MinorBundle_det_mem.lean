-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:33.526486+00:00
-- url     : https://prove2.me/submissions/ce8c04b2-5b73-4185-9202-8e137e278b76

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {G : Matrix J J Ω} (hG : ∀ i j, G i j ∈ S) : G.det ∈ S := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hG _ _)
end GlobalTheory.ZH.MinorBundle
