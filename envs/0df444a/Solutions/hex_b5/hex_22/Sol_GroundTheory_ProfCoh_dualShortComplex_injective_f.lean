-- Prove2me | solution 1 for GroundTheory.ProfCoh.dualShortComplex_injective_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:26.27729+00:00
-- url     : https://prove2.me/submissions/70d7e476-4902-4e13-b0d4-898da32b26c8

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
attribute [local instance 3000] Submodule.Quotient.module
variable (D : Rep.{u} (ULift.{u} ℤ) G)
variable {D}
namespace GroundTheory.ProfCoh
theorem _root_.solution {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)}
    (hS : S.ShortExact) : Function.Injective (dualShortComplex D S).f.hom := by
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  intro f₁ f₂ h
  refine LinearMap.ext fun c => ?_
  obtain ⟨b, rfl⟩ := hg c
  exact LinearMap.congr_fun h b
end GroundTheory.ProfCoh
