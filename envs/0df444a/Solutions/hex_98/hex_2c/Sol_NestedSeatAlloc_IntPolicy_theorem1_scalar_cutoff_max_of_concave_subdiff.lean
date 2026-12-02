-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.theorem1_scalar_cutoff_max_of_concave_subdiff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:23.909823+00:00
-- url     : https://prove2.me/submissions/f0da8ba5-0254-4d65-ab72-6c064fc91a22

import Mathlib
import Theorems.hex_23.hex_7d.Thm_endpoint_secants_of_inSubdiff
import Theorems.hex_b8.hex_7a.Thm_normalized_mono_of_endpoint_secants
import Theorems.hex_05.hex_23.Thm_NestedSeatAlloc_IntPolicy_clamped_surplus_optimal
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
open MeasureTheory ProbabilityTheory
open NestedSeatAlloc.IntPolicy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution
    (g : ℝ → ℝ) (fare p x s : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hconcave : ConcaveOn ℝ (Set.Ici 0) g) (hsubdiff : InSubdiff g p fare) :
    ∀ q, 0 ≤ q →
      fare * min x (max 0 (s - q)) + g (s - min x (max 0 (s - q))) ≤
        fare * min x (max 0 (s - p)) + g (s - min x (max 0 (s - p))) := by
  intro q hq
  obtain ⟨hl, hr⟩ := endpoint_secants_of_inSubdiff g p fare hp hconcave hsubdiff
  obtain ⟨hm, ha⟩ := normalized_mono_of_endpoint_secants g p fare hp hconcave hl hr
  have h := clamped_surplus_optimal g fare p s x q hp hs hx hq
    (fun u v hu huv hv => hm ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv)
    (fun u v hu huv => ha hu (hu.trans huv) huv)
  simpa only [min_comm, max_comm] using h
