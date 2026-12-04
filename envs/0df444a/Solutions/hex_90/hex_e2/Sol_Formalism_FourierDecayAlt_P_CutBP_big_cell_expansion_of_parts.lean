-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.big_cell_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:31:35.332767+00:00
-- url     : https://prove2.me/submissions/88fa29c8-7795-4d43-a6b0-a1787057fe89

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Theorems.hex_48.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutBP_family_expansion_of_parts
import Theorems.hex_34.hex_df.Thm_Formalism_FourierDecayAlt_P_CutBP_coefficient_growth_le_power
import Theorems.hex_ed.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_big_cell_expansion_of_family
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b C₃ CH : ℝ) (a₁ : ℕ)
    (d : PieriExpansionData P Wp Wq) (hf : f = unitF p (d.J d.lam)) (hb : 2 ≤ b) (hn : (d.n : ℝ) ≤ b) (hH : 0 ≤ d.H)
    (hHb : d.H ≤ b ^ (CH * ((2 * P.r + 2 : ℕ) : ℝ))) (hC : CH / 2 + 5 / 8 ≤ C₃) (hc0 : P.r + 1 ≤ d.c0)
    (hrange : (P.r + 1) * a₁ + d.c0 ≤ d.q0)
    (hP : PieriExpansion p d) (hT : PieriCoefficientBound d) (hD : PieriDegreeConditions p d) (hM : PieriMeasurability p d) : BigCellDerivativeExpansion p f b C₃ a₁ :=
  big_cell_expansion_of_family p f b C₃ a₁ (by linarith)
    (family_expansion_of_parts p f b C₃ a₁ d hf hH hc0 hrange (coefficient_growth_le_power d.n P.r b d.H CH C₃ hb hn hH hHb hC) hP hT hD hM)
end Formalism.FourierDecayAlt.P.CutBP
