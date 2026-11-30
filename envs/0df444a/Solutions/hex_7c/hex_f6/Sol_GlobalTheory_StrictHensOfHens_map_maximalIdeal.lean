-- Prove2me | solution 1 for GlobalTheory.StrictHensOfHens.map_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:31.696652+00:00
-- url     : https://prove2.me/submissions/f1801694-6960-49f8-93e5-d2295dc9812c

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
import Theorems.hex_2b.hex_a2.Thm_GlobalTheory_StrictHensOfHens_map_maximalIdeal_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
open Polynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]
namespace GlobalTheory.StrictHensOfHens
theorem _root_.solution :
    (maximalIdeal R).map (algebraMap R (SH R Ω)) = maximalIdeal (SH R Ω) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) fun s hs => ?_
  · exact fun h => hr (IsLocalHom.map_nonunit _ h)
  obtain ⟨E, a, rfl⟩ := exists_ofA s
  have ha : a ∈ maximalIdeal (Lift R Ω E) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_ofA_iff]; exact hs
  rw [← map_maximalIdeal_lift] at ha
  have := Ideal.mem_map_of_mem (ofA R Ω E : Lift R Ω E →+* SH R Ω) ha
  rwa [Ideal.map_map, show ((ofA R Ω E : Lift R Ω E →+* SH R Ω)).comp (algebraMap R _) =
    algebraMap R (SH R Ω) from RingHom.ext (ofA_algebraMap E)] at this
end GlobalTheory.StrictHensOfHens
