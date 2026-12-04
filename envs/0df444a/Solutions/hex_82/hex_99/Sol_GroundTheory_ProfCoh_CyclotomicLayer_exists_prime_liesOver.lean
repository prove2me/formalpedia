-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:32.998785+00:00
-- url     : https://prove2.me/submissions/5b964ac7-a328-4857-bda3-2ccd8f8182d9

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Theorems.hex_52.hex_3f.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_prime_eq_span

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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable {K : FiniteSubfield} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.1))
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution :
    ∃ p : ℕ, p.Prime ∧ ∀ P : Ideal (𝓞 ℚ̄), P.comap (ringOfIntegersIncl K.1) = v.asIdeal →
      P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hne : v.asIdeal.comap (algebraMap ℤ (𝓞 K.1)) ≠ ⊥ := by
    have : v.asIdeal.LiesOver (v.asIdeal.under ℤ) := ⟨rfl⟩
    exact Ideal.under_ne_bot ℤ v.ne_bot
  obtain ⟨p, hp, hJ⟩ := exists_prime_eq_span _ hne
  refine ⟨p, hp, fun P hP => ⟨?_⟩⟩
  rw [← hJ, ← hP, Ideal.under, Ideal.comap_comap]
  congr 1
end GroundTheory.ProfCoh.CyclotomicLayer
