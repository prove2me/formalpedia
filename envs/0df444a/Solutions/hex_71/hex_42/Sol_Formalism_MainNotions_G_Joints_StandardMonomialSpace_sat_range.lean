-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:36:23.262841+00:00
-- url     : https://prove2.me/submissions/0fd62643-a691-45d9-ab94-f79dd775dfff

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
open Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R σ τ : Type*} [CommRing R] [IsDomain R] (g : τ → σ) (hg : Function.Injective g)
    (f : MvPolynomial σ R) (a : R) (ha : a ≠ 0) (h : ∃ q, rename g q = a • f) : ∃ q, rename g q = f := by
  classical
  obtain ⟨q, hq⟩ := h
  refine exists_rename_eq_of_vars_subset_range f g hg ?_
  intro i hi
  have hi' : i ∈ (a • f).vars := by
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi
    rw [mem_vars_iff_mem_support]
    obtain ⟨d, hd, hid⟩ := hi
    exact ⟨d, by rwa [support_smul_eq ha], hid⟩
  rw [← hq] at hi'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename g q hi')
  exact ⟨x, rfl⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
