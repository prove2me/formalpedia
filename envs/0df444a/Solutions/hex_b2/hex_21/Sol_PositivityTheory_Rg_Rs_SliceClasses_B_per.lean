-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.B_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:11.631766+00:00
-- url     : https://prove2.me/submissions/58e354fb-3ada-48a8-bca5-601df5e8d346

import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
import Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
import Theorems.hex_44.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsLeftInvariant_unipGL_vadd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution {r : ℕ} {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ) (g : AdelicGLn.AdelicGL K n)
    (ξ : UPos n r → K) (x : UPos n r → 𝔸[K]) :
    φ (unipGL (fun i => algebraMap K 𝔸[K] (ξ i) + x i) * g) = φ (unipGL x * g) :=
  hφ.unipGL_vadd g ⟨fun p => algebraMap K 𝔸[K] (ξ p), ξ, rfl⟩ x
end PositivityTheory.Rg.Rs.SliceClasses
