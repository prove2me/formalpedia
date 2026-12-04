-- Prove2me | solution 1 for PositivityTheory.RgJS.PrimeSumConvergence.conv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:22:50.345487+00:00
-- url     : https://prove2.me/submissions/318fa898-c44c-4b86-b41c-5adefa783173

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
import Theorems.hex_3e.hex_16.Thm_GroundTheory_Global_summable_absNorm_rpow_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.PrimeSumConvergence
variable {E : Type} [Field E] [NumberField E]
theorem solution (S : Finset (HeightOneSpectrum (𝓞 E))) (σ : ℝ) (hσ : 1 < σ) :
    Summable fun w : Off E S => (nq w : ℝ) ^ (-σ) := by
    exact (GroundTheory.Global.summable_absNorm_rpow_neg (L := E) hσ).subtype {w | w ∉ S}
