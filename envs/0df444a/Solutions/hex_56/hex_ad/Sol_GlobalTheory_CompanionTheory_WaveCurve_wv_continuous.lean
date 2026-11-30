-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.wv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:44.583136+00:00
-- url     : https://prove2.me/submissions/9341978d-c375-4e33-b131-cab3a112c830

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_26.hex_81.Thm_GlobalTheory_CompanionTheory_WaveCurve_sg_continuous
import Theorems.hex_6f.hex_16.Thm_GlobalTheory_CompanionTheory_WaveCurve_cut_continuous
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (c : ℝ) (N j : ℕ) (t : ℝ) : Continuous (wv c N j t) := by
  have hW : Continuous fun y : ℝ => cut c y * ((1 + y ^ 2) ^ N)⁻¹ := by
    refine (cut_continuous c).mul (Continuous.inv₀ (by fun_prop) fun y => ?_)
    positivity
  have hs := sg_continuous
  have hH : Continuous fun y : ℝ =>
      (if Even j then Complex.cosh else Complex.sinh) ((t : ℂ) * sg(y)) := by
    split_ifs
    · exact Complex.continuous_cosh.comp (continuous_const.mul hs)
    · exact Complex.continuous_sinh.comp (continuous_const.mul hs)
  unfold wv chj
  exact (Complex.continuous_ofReal.comp hW).mul ((hs.pow j).mul hH)
end GlobalTheory.CompanionTheory.WaveCurve
