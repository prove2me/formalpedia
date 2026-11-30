-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.mem_BdG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:58.027128+00:00
-- url     : https://prove2.me/submissions/7578a599-902b-432d-b7c4-7893ab9879c6

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution {K : Cx R} {X : Scheme.{0}} {U : X.Opens} {n : ℤ} {W : X.Opens} (a : Sec (K.X n) W.toScheme) :
    a ∈ BdG K U n W ↔ Bd K (W.ι ⁻¹ᵁ U) n a := by
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
