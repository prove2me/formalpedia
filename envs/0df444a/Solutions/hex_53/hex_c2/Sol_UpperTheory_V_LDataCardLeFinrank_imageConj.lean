-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.imageConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:55:26.946469+00:00
-- url     : https://prove2.me/submissions/6c0da593-578f-4d3e-bca1-378e89113c86

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Definitions.hex_98.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ImageConj
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_Cut_ShaBound_conj_mem_Dec
import Theorems.hex_c4.hex_b0.Thm_P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A A' : ValuationSubring Ω), IsPlaceOver A v → IsPlaceOver A' v → decImage F l A = decImage F l A' ∧ ineImage F l A = ineImage F l A' := by
  intro F Ω _ _ _ _ _ l _ v
  have hc : ∀ g σ : G F Ω, cycZ F Ω l (g⁻¹ * σ * g) = cycZ F Ω l σ := fun g σ => by
    rw [map_mul, map_mul, map_inv, mul_comm _ (cycZ F Ω l σ), inv_mul_cancel_right]
  have key : ∀ A A' : ValuationSubring Ω, IsPlaceOver A v → IsPlaceOver A' v →
      decImage F l A' ≤ decImage F l A ∧ ineImage F l A' ≤ ineImage F l A := by
    intro A A' hA hA'
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_isPlaceOver (F := F) hA hA'
    constructor
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨_, GlobalTheory.Cut.ShaBound.conj_mem_Dec hσ, hc g σ⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨_, GlobalTheory.Cut.ShaBound.conj_mem_Ine' hσ, hc g σ⟩
  intro A A' hA hA'
  exact ⟨le_antisymm (key A' A hA' hA).1 (key A A' hA hA').1,
    le_antisymm (key A' A hA' hA).2 (key A A' hA hA').2⟩
end UpperTheory.V.LDataCardLeFinrank
