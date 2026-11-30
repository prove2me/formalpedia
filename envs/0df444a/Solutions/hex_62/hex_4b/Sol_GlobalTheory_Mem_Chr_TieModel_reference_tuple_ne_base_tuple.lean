-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.TieModel.reference_tuple_ne_base_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:12:40.851301+00:00
-- url     : https://prove2.me/submissions/1c2b2b5b-11c7-4f5d-bcd5-1a684697a2be

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_Mem_Chr_TieModel_exists_place_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.TieModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace GlobalTheory.Mem.Chr.TieModel
theorem _root_.solution (Tp : TupTied D C nch) : D.what₂.mu0 ≠ D.what₂.muStar := by
  intro h
  have h1 : C.del = 1 := by rw [← Tp.xi_star, ← h, Tp.trueColumnChoices_heckeChar_reference_eq_one]
  obtain ⟨v, hv⟩ := exists_place_over (L := D.host.E) D.host.pde_prime
  have := (C.isDel.ine v hv 1).1 fun x _ => by rw [h1, pow_one]; rfl
  omega
end GlobalTheory.Mem.Chr.TieModel
