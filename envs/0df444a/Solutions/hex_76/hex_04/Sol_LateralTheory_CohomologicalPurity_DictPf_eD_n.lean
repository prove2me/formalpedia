-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.eD_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:53.372478+00:00
-- url     : https://prove2.me/submissions/42b85d01-453e-4bb3-b7c6-0fe3cad20824

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U) :
    disc.map (Qmap f U' U h) ≫ (eD hB U).hom = (eD hB U').hom ≫ dbl.map (opnMap f U' U h) :=
  hB.choose_spec.2.2 f U' U h
end LateralTheory.CohomologicalPurity.DictPf
