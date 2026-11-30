-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_vars_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:03.20721+00:00
-- url     : https://prove2.me/submissions/20168f10-ccd5-404f-8b79-2bb68857c90b

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R ι : Type} [CommRing R] {n : ℕ} {d : ι → ℕ} {g : MvPolynomial (ι × Fin n) R}
    (hg : g ∈ Pol R n d) {u : ι × Fin n} (hu : u ∈ g.vars) : d u.1 ≠ 0 := by
  obtain ⟨m0, hm, hum⟩ := (mem_vars_iff_mem_support u).mp hu
  have := mem_Pol_iff.mp hg m0 hm u.1
  rw [← this]
  unfold multideg
  intro h
  have := (Finset.sum_eq_zero_iff.mp h) u.2 (Finset.mem_univ _)
  exact (Finsupp.mem_support_iff.mp hum) this
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
