-- Prove2me | solution 1 for GlobalTheory.SS.FrobModel.not_frobG_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:40:55.977845+00:00
-- url     : https://prove2.me/submissions/219a0159-481c-4765-9ef8-c3edd6cfd013

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.FrobModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
namespace GlobalTheory.SS.FrobModel
theorem _root_.solution {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] (F : End G) : ¬ FrobG G F 0 := by
  intro h
  obtain ⟨x⟩ : Nonempty G.left := ⟨(η[G]).left (⊥ : PrimeSpectrum k)⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨m, hm, e, h'⟩ := h.2 U hU 0
  rw [map_zero, zero_pow (by omega : m ≠ 0), pow_zero] at h'
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  exact zero_ne_one h'
end GlobalTheory.SS.FrobModel
