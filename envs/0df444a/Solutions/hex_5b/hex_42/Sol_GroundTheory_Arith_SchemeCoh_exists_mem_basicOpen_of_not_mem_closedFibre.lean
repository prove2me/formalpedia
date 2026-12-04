-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_mem_basicOpen_of_not_mem_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:40.310899+00:00
-- url     : https://prove2.me/submissions/f239c872-e3c6-436f-a37c-c3b50685fe17

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_92.hex_c2.Thm_GroundTheory_Arith_SchemeCoh_mem_basicOpen_algebraMap_iff
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (X : Scheme.{u})
  [X.Over (Spec (.of A))]
variable {X}
omit [IsNoetherianRing A]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {x : X} (hx : x ∉ closedFibre (A := A) X) :
    ∃ a ∈ maximalIdeal A, x ∈ X.basicOpen (algebraMap A Γ(X, ⊤) a) := by
  set y := (X ↘ Spec (.of A)).base x
  have hne : y ≠ closedPoint A := hx
  have hnot : ¬ (maximalIdeal A ≤ y.asIdeal) := by
    intro h
    apply hne
    exact PrimeSpectrum.ext (le_antisymm (le_maximalIdeal y.isPrime.ne_top) h)
  obtain ⟨a, ha, hay⟩ := Set.not_subset.1 hnot
  exact ⟨a, ha, (mem_basicOpen_algebraMap_iff x a).2 hay⟩
end GroundTheory.Arith.SchemeCoh
