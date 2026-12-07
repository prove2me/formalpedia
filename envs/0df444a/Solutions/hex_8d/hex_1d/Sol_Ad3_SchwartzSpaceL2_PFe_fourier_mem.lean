-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.PFe.fourier_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:52.74852+00:00
-- url     : https://prove2.me/submissions/a7607a4e-d5d2-4ccb-ac24-9cad40dddbd6

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace Ad3.SchwartzSpaceL2.PFe
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) {f : F → ℂ} (hf : f ∈ schwartzBruhat F) :
    localFourier (selfDualMeasure ψ) ψ f ∈ schwartzBruhat F :=
  localFourier_mem_schwartzBruhat (μ := selfDualMeasure ψ) (hψ := hψ.1) (hψ1 := hψ.2.1) hf
end Ad3.SchwartzSpaceL2.PFe
