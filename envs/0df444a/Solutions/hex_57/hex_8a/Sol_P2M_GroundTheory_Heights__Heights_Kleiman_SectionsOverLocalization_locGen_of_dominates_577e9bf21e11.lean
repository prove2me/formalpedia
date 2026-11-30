-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:45.12548+00:00
-- url     : https://prove2.me/submissions/cd07f4fe-21e0-437c-9da1-009a6ebcf501

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω}
    (h : IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) : LocGen S x x' := by
  intro c hc p hp
  have := hp
  obtain ⟨_, ⟨c₀, hc₀, q, hq, rfl⟩, hle, -⟩ :=
    h _ ⟨c, fun k => by cases k; exact hc, p, hp, rfl⟩
  have := hq
  refine ⟨c₀ (), hc₀ (), fun a => hle ?_⟩
  refine mem_locIn.mpr ⟨⟨_, Algebra.subset_adjoin ⟨⟨(), a⟩, rfl⟩⟩, 1, one_not_mem_of_prime hq, ?_⟩
  rw [OneMemClass.coe_one, div_one]
  rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
