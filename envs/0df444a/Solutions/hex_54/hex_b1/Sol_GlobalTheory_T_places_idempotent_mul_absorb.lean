-- Prove2me | solution 1 for GlobalTheory.T.places_idempotent_mul_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:01:24.172349+00:00
-- url     : https://prove2.me/submissions/ee962df2-5ebf-40c1-86a2-023e4e415b5d

import Mathlib
import Definitions.hex_7e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlacesIdempotentMulAbsorb
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlacesIdempotentMulAbsorbStatement
import Theorems.hex_1e.hex_d5.Thm_GlobalTheory_CompanionTheory_SaGen_idem_mul_eq_of_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {A₁ B₁ : Finset (InfinitePlace F)} {A₂ B₂ : Finset (HeightOneSpectrum (𝓞 F))} {a b : AF F}, IsPlacesIdem A₁ A₂ a → IsPlacesIdem B₁ B₂ b → A₁ ⊆ B₁ → A₂ ⊆ B₂ → b * a = a := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.idem_mul_eq_of_subset | exact GlobalTheory.CompanionTheory.SaGen.idem_mul_eq_of_subset | (intros; apply GlobalTheory.CompanionTheory.SaGen.idem_mul_eq_of_subset <;> assumption)
end _root_.GlobalTheory.T
