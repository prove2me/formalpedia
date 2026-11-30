-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.exists_idealFiniteAdeles2_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:32.637835+00:00
-- url     : https://prove2.me/submissions/4b5ccdc1-fdff-4f60-9892-db1f1eaa60ab

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Theorems.hex_a8.hex_5c.Thm_GroundTheory_Automorphic_Adele2_mem_idealFiniteAdeles2
import Theorems.hex_39.hex_33.Thm_GroundTheory_Global_exists_idealFiniteAdeles_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {W : Set (Fin 2 → 𝔸ᶠ[K])} (hW : W ∈ 𝓝 0) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (idealFiniteAdeles2 I : Set (Fin 2 → 𝔸ᶠ[K])) ⊆ W := by
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨J, -, t, ht, hJt⟩ := hW
  have hU : (⋂ i, t i) ∈ 𝓝 (0 : 𝔸ᶠ[K]) := Filter.iInter_mem.mpr fun i ↦ ht i
  obtain ⟨I, hI⟩ := exists_idealFiniteAdeles_subset hU
  refine ⟨I, fun x hx ↦ hJt fun i _ ↦ ?_⟩
  exact Set.mem_iInter.mp (hI ((mem_idealFiniteAdeles2.mp hx) i)) i
end GroundTheory.Automorphic.Adele2
