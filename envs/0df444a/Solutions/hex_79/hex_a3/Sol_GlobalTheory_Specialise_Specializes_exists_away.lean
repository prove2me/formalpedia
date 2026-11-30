-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.exists_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:09.869889+00:00
-- url     : https://prove2.me/submissions/911bf4ef-bb95-4bff-adf4-28848bf0cc34

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_d2.hex_ee.Thm_GlobalTheory_Specialise_Specializes_exists_valR
import Theorems.hex_24.hex_26.Thm_GlobalTheory_Specialise_Specializes_valR_eq_awayEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution (h : Specializes hi ev p b x y) {U : X.Opens} (hU : ⊤ ≤ y ⁻¹ᵁ U) (g : Γ(X, U)) :
    ∃ (r : R) (hr : ev r ≠ 0) (hg : valR x U g ∈ awayRing i r), valR y U g = awayEv hi ev hr ⟨_, hg⟩ := by
  obtain ⟨a, s, hs, e, -⟩ := h.exists_valR hU g
  have hg := (mem_awayRing (ne_zero_of_ev hi hs)).2 ⟨1, a, by rw [pow_one, e]⟩
  exact ⟨s, hs, hg, h.valR_eq_awayEv hU hs hg⟩
end Specializes
end GlobalTheory.Specialise
