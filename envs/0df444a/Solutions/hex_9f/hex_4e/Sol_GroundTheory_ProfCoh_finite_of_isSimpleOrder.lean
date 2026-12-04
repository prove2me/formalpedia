-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_of_isSimpleOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:03.113498+00:00
-- url     : https://prove2.me/submissions/c90a9309-2330-4782-8949-01d20f8293df

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_8e.hex_6d.Thm_GroundTheory_ProfCoh_exists_finite_stable_submodule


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
attribute [local instance 2000] Rep.hV2
omit [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) (A : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep A] (hsimple : IsSimpleOrder (Subrepresentation A.ρ))
    (hA : ∀ a : A, p • a = 0) : Finite A := by
  by_cases hnt : Nontrivial A
  · obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    obtain ⟨W, hW, hWfin, haW⟩ := exists_finite_stable_submodule A hp.pos
      (fun a => ⟨1, by rw [pow_one]; exact hA a⟩) a₀
    let W' : Subrepresentation A.ρ := ⟨W, fun g v hv => hW g hv⟩
    rcases hsimple.eq_bot_or_eq_top W' with h | h
    · exfalso
      have : a₀ ∈ W'.toSubmodule := haW
      rw [h] at this
      exact ha₀ ((Submodule.mem_bot _).1 this)
    · have hall : ∀ a : A, a ∈ W := fun a => by
        have : a ∈ (⊤ : Subrepresentation A.ρ).toSubmodule := Submodule.mem_top
        rw [← h] at this
        exact this
      exact Finite.of_injective (fun x : A => (⟨x, hall x⟩ : W)) fun x y h => congrArg Subtype.val h
  · rw [not_nontrivial_iff_subsingleton] at hnt
    infer_instance
end GroundTheory.ProfCoh
