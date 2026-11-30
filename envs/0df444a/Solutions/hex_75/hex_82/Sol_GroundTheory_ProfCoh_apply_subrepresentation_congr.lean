-- Prove2me | solution 1 for GroundTheory.ProfCoh.apply_subrepresentation_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:18:44.722395+00:00
-- url     : https://prove2.me/submissions/12bfff38-da7a-49fc-8a2d-b99f638baa51

import Mathlib
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Definitions.hex_d6.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PowDefs
import Definitions.hex_d5.hex_b4.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ApplySubrepresentationCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u w
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] {R : Type w} [CommMonoid R]
omit [CommMonoid R]
namespace GroundTheory.ProfCoh
theorem _root_.solution (χ : (A : Rep.{u} k G) → [IsDiscreteRep A] → R)
    {A : Rep.{u} k G} [IsDiscreteRep A] {W W' : Submodule k A} (h : W = W')
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) (hW' : ∀ g, W' ≤ W'.comap (A.ρ g)) :
    χ (Rep.subrepresentation A W hW) = χ (Rep.subrepresentation A W' hW') := by
  subst h
  rfl
end GroundTheory.ProfCoh
