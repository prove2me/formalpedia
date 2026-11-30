-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_rangeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:23.647137+00:00
-- url     : https://prove2.me/submissions/926a72a2-4285-45a6-b512-fb92cdd14c61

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
theorem _root_.solution :
    Nat.card D = Nat.card ↥(D ⊓ LinearMap.ker T) * Nat.card ↥(D.map T) := by
  let f : D →ₗ[k] D.map T := T.restrict (p := D) (q := D.map T) (fun x hx => ⟨x, hx, rfl⟩)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [card_eq_card_ker_mul_card_range f, LinearMap.range_eq_top.2 hsurj]
  congr 1
  · exact Nat.card_congr
      { toFun := fun y => ⟨y.1.1, y.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 y.2)⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext z.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact Nat.card_congr (Submodule.topEquiv).toEquiv
end GroundTheory.ProfCoh
