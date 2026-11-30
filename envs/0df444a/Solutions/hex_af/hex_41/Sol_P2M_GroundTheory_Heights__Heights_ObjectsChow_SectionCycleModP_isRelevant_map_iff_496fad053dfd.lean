-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:52.475261+00:00
-- url     : https://prove2.me/submissions/6bc74a2b-70af-4c36-b73d-1f7d087341b9

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
import Theorems.hex_c1.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_comap_map_red_bd3b79ee48f3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
theorem _root_.solution (hF : Function.Surjective (Int.castRingHom F)) {W' : Ideal (MRing (PBlk n))}
    (hk : RingHom.ker (red n F) ≤ W') :
    IsRelevant (W'.map (red n F)) ↔ ReciprocityTheory.ChartRestriction.G.Geo.IsRelevant W' := by
  have hmem : ∀ j : Fin n, (X j : MvPolynomial (Fin n) F) ∈ W'.map (red n F) ↔
      (X ⟨(), j⟩ : MRing (PBlk n)) ∈ W' := by
    intro j
    rw [← red_X, ← Ideal.mem_comap, comap_map_red hF hk]
  simp only [IsRelevant, ReciprocityTheory.ChartRestriction.G.Geo.IsRelevant, hmem]
  exact ⟨fun ⟨j, hj⟩ k => ⟨j, by cases k; exact hj⟩, fun h => h ()⟩
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
