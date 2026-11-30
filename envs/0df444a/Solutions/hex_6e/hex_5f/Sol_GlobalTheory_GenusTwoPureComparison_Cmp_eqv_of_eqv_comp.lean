-- Prove2me | solution 1 for GlobalTheory.GenusTwoPureComparison.Cmp.eqv_of_eqv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:16.057324+00:00
-- url     : https://prove2.me/submissions/c9c16781-734d-4289-98b3-b6b1bf8f272c

import Mathlib
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
import Definitions.hex_64.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureMaximalResidueOfAlgClosedStatement
import Definitions.hex_20.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidueStatement
import Definitions.hex_8d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAicLocalSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {R : Type} [CommRing R] (F : Shv R)
namespace GlobalTheory.GenusTwoPureComparison.Cmp
theorem _root_.solution {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} (hf : Eqv R f F) (hfg : Eqv R (f ≫ g) F) :
    Eqv R g F := by
  intro n
  have h : ∀ x, pull R (f ≫ g) F n x = pull R f F n (pull R g F n x) := pull_comp R f g F n
  refine ⟨fun x y hxy => (hfg n).1 (by rw [h, h, hxy]), fun y => ?_⟩
  obtain ⟨x, hx⟩ := (hfg n).2 (pull R f F n y)
  exact ⟨x, (hf n).1 (by rw [← h, hx])⟩
end GlobalTheory.GenusTwoPureComparison.Cmp
