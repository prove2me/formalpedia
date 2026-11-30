-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.dt_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:14:23.638439+00:00
-- url     : https://prove2.me/submissions/3daedede-dc4a-4a7c-bc0c-9e561701984e

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_dt_eq_fderiv
import Theorems.hex_7d.hex_b4.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_isOpen_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveZ
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveZ
theorem _root_.solution {U : ℝ → Mat n → V}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Set.univ ×ˢ GLs n)) :
    ContDiffOn ℝ ∞ (Function.uncurry (Dt U)) (Set.univ ×ˢ GLs n) := by
  have hopen := GlobalTheory.CompanionTheory.WaveMult.ZJoint.isOpen_dom n
  refine (((contDiffOn_infty_iff_fderiv_of_isOpen hopen).1 hU).2.clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × PositivityTheory.RgTw.Mat n =>
      ((1 : ℝ), (0 : PositivityTheory.RgTw.Mat n))) _)).congr ?_
  rintro ⟨t, g⟩ ⟨-, hg⟩
  exact GlobalTheory.CompanionTheory.WaveMult.WaveZ.dt_eq_fderiv hU hg
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
