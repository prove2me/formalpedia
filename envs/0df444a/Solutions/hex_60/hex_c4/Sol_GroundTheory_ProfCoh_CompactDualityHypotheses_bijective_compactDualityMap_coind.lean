-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactDualityHypotheses.bijective_compactDualityMap_coind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:13:32.680364+00:00
-- url     : https://prove2.me/submissions/9d5ca27a-67c1-4e53-847f-4ab2890e055d

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_c4.hex_d8.Thm_GroundTheory_ProfCoh_bijective_coindDualCompactMap
import Theorems.hex_d5.hex_30.Thm_GroundTheory_ProfCoh_compactDualityMap_coind
import Theorems.hex_87.hex_75.Thm_GroundTheory_ProfCoh_bijective_of_bijective_comp
import Theorems.hex_5d.hex_fc.Thm_GroundTheory_ProfCoh_inv_shapiroMap_apply
import Theorems.hex_5e.hex_32.Thm_GroundTheory_ProfCoh_shapiroMap_inv_apply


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactDualityHypotheses
variable (H : CompactDualityHypotheses φ n D t U₀)
include H
namespace GroundTheory.ProfCoh.CompactDualityHypotheses
theorem _root_.solution (U : OpenSubgroup G) (hU : U ≤ U₀) {r s : ℕ}
    (h : r + s = 3) :
    Function.Bijective (compactDualityMap φ D h t
      (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) := by
  have hD := nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv
  have hsh : Function.Bijective (shapiroMap U (zmodRep.{u} (U : Subgroup G) n) r) :=
    Function.bijective_iff_has_inverse.2 ⟨inv (shapiroMap U _ r), inv_shapiroMap_apply U r,
      shapiroMap_inv_apply U r⟩
  exact bijective_of_bijective_comp (H.bijective_base U hU h) hsh
    (bijective_coindDualCompactMap φ hD U s) (compactDualityMap_coind φ hD U t h)
end GroundTheory.ProfCoh.CompactDualityHypotheses
