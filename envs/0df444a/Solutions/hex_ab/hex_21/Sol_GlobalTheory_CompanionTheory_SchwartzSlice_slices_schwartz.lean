-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchwartzSlice.slices_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:00.298548+00:00
-- url     : https://prove2.me/submissions/8f859984-504c-4b89-98c0-d44bfa67dc78

import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_SchwartzSlice_sliceMap_temperate
import Theorems.hex_1e.hex_a7.Thm_GlobalTheory_CompanionTheory_SchwartzSlice_sliceMap_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchwartzSlice
open Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.SchwartzSlice
theorem _root_.solution : Ad3.K.LC.C.SlS := by
  intro Ψ X
  refine ⟨SchwartzMap.compCLM ℂ (sliceMap_temperate X) (sliceMap_upper X) Ψ, ?_⟩
  funext q
  rfl
end GlobalTheory.CompanionTheory.SchwartzSlice
