-- Prove2me | solution 1 for GroundTheory.ProfCoh.rangeStepComplex_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:17.182254+00:00
-- url     : https://prove2.me/submissions/7f254d6b-9f2d-4054-9280-dffbca997fd3

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind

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
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Rep.{u} k G} (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g))
  (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
namespace GroundTheory.ProfCoh
theorem _root_.solution : (rangeStepComplex T hT D hD).ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
      ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hTy : T y.1 = 0 := congrArg Subtype.val hy
    exact ⟨⟨y.1, y.2, hTy⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 (Submodule.inclusion_injective inf_le_left)
  epi_g := (Rep.epi_iff_surjective _).2 (by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
end GroundTheory.ProfCoh
