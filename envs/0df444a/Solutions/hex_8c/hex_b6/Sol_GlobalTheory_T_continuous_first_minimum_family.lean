-- Prove2me | solution 1 for GlobalTheory.T.continuous_first_minimum_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:09.694488+00:00
-- url     : https://prove2.me/submissions/29cfed7e-b744-4c1e-9a82-fb79960b8183

import Mathlib
import Definitions.hex_5b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousFirstMinimumFamily
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_35.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousFirstMinimumFamilyStatement
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_continuous_first_minimum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (X : Type) [TopologicalSpace X] (R : X → RiemLat E g Λ), (∀ v, Continuous fun x => (R x).P v) → (Continuous fun x => (R x).Hm) → Continuous fun x => (R x).lam1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.continuous_first_minimum | exact GlobalTheory.CompanionTheory.Ar.Cusp.continuous_first_minimum | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.continuous_first_minimum <;> assumption)
end _root_.GlobalTheory.T
