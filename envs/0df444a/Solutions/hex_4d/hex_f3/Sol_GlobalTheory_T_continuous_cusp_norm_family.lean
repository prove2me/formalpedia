-- Prove2me | solution 1 for GlobalTheory.T.continuous_cusp_norm_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:21:58.736117+00:00
-- url     : https://prove2.me/submissions/12820a3f-7722-4403-b8da-e32da9b1627a

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamily
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_5d.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamilyStatement
import Theorems.hex_13.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_continuous_nz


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (X : Type) [TopologicalSpace X] (R : X → RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (I : Submodule (𝓞 E) Λ), (∀ v, Continuous fun x => (R x).P v) → (Continuous fun x => (R x).Hm) → Continuous fun x => (R x).nz σ I := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_nz | exact GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_nz | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_nz <;> assumption)
end _root_.GlobalTheory.T
