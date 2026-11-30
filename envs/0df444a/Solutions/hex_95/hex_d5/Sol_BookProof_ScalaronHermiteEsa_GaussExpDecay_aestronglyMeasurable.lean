-- Prove2me | solution 1 for BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:18:56.978289+00:00
-- url     : https://prove2.me/submissions/4cc21acd-76f0-4161-8166-db526890ec24

-- Generated from ChapterScalaronHermiteEsa.lean — solution of BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.ScalaronHermiteEsa




open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {u : Vd d → ℂ} (hu : GaussExpDecay u) :
    AEStronglyMeasurable u (volume : Measure (Vd d)) := by

  have h0 := (hu 0).aestronglyMeasurable
  simp only [zero_mul, Real.exp_zero, one_mul] at h0
  have hinv : Continuous fun x : Vd d => (((gaussD x)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_gaussD.inv₀ fun x => ne_of_gt (gaussD_pos x))
  refine (hinv.aestronglyMeasurable.mul h0).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (gaussD_pos x)),
    Complex.ofReal_one, one_mul]
