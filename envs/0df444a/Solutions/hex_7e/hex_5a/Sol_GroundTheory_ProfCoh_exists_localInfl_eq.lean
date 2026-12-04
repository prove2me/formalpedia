-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_localInfl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:21.897064+00:00
-- url     : https://prove2.me/submissions/1b340d7e-6739-4885-bdac-bd7fa8bf6e81

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_83.hex_d2.Thm_GroundTheory_ProfCoh_exists_localCochains_eq
import Theorems.hex_c9.hex_09.Thm_P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0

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
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
set_option maxHeartbeats 4000000
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ)
    (x : cohomology (galUnitsZ (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1))) n) :
    ∃ (p : GLevel K) (y : cohomology (localLevelRep ι p.1) n), (localInfl ι p.1 n).hom y = x := by
  have hz := (ModuleCat.epi_iff_surjective ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
    (AlgebraicClosure (v.adicCompletion K.1)))).homologyπ n)).1 inferInstance x
  obtain ⟨z, rfl⟩ := hz
  have hc := exists_localCochains_eq ι n (((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
    (AlgebraicClosure (v.adicCompletion K.1)))).iCycles n).hom z)
  obtain ⟨p, y₀, hy₀⟩ := hc
  have hy := exists_localInfl_eq_homologyπ ι p.1 n z y₀ hy₀
  obtain ⟨y, hy⟩ := hy
  exact ⟨p, y, hy⟩
end GroundTheory.ProfCoh
