-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.psiL_eq_fsv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:03.836906+00:00
-- url     : https://prove2.me/submissions/8cb62748-936f-49b1-91b7-eb328e7f071b

import Definitions.hex_88.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormPos
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Theorems.hex_47.hex_54.Thm_Formalism_FourierDecayAlt_P_PBL_lamS_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : (0 : ℝ) < S.g) (j : ℕ) (l c : ℂ) :
    KB.psiL S l c = P5.fsv (sW S j l) ((lamS S j : ℂ) * c) := by
  have hl := lamS_pos S hg j
  unfold KB.psiL P5.fsv sW
  congr 1
  set lm := lamS S j with hlm
  set A : ℝ := 2 * Real.pi / ((S.g : ℝ) * lm) with hA
  have hAl : A * lm = 2 * Real.pi / (S.g : ℝ) := by
    rw [hA]
    field_simp
  have hz : l * c + (starRingEnd ℂ) l * (starRingEnd ℂ) c = ((2 * (l * c).re : ℝ) : ℂ) := by
    rw [← map_mul, Complex.add_conj]
  rw [map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  calc 2 * (Real.pi : ℂ) * Complex.I * (((2 * (l * c).re / (S.g : ℝ)) : ℝ) : ℂ)
      = Complex.I * ((A * lm : ℝ) : ℂ) * ((2 * (l * c).re : ℝ) : ℂ) := by
        rw [hAl]; push_cast; ring
    _ = Complex.I * (A : ℂ) * l * ((lm : ℂ) * c) -
          -Complex.I * (A : ℂ) * (starRingEnd ℂ) l * ((lm : ℂ) * (starRingEnd ℂ) c) := by
        rw [← hz]; push_cast; ring
end Formalism.FourierDecayAlt.P.PBL
