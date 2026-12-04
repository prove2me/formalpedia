-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_dense_compl_21289ebcf42c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:05:12.681306+00:00
-- url     : https://prove2.me/submissions/0ee9a0c1-e377-4d1a-8684-3691c7d64b35

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
open SncBlowup
open GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
namespace GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
theorem _root_.solution {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {T : Set X}
    (hT : Dense Tᶜ) : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ T := fun C hC h => by
  obtain ⟨o, ho, hne, hoC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨x, hx, hxT⟩ := hT.inter_open_nonempty o ho hne
  exact hxT (h (hoC hx))
end GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
