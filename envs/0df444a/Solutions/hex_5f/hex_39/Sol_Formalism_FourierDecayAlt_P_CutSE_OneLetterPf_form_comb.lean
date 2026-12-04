-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.form_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:49:52.595485+00:00
-- url     : https://prove2.me/submissions/926316aa-da94-4640-b0be-883d6ad2a9f3

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_d2.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_hsSum_int
import Theorems.hex_d9.hex_83.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_pairSum_eq
import Theorems.hex_e8.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_int4
import Theorems.hex_a7.hex_96.Thm_Formalism_FourierDecayAlt_P5_HerD_formIntOuter_of_l2I
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
theorem _root_.solution (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (i : Fin (r + 1))
    (c1 : Fin r → ℂ) (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Ix S → RadSp k r z z' π π') (c d : ℂ)
    (h0 : ∀ b, x0 b ∈ lcSub k r z z' π π' ∧ y0 b ∈ lcSub k r z z' π π')
    (h1 : ∀ b, x1 b ∈ lcSub k r z z' π π' ∧ y1 b ∈ lcSub k r z z' π π')
    (h2 : ∀ b, x2 b ∈ lcSub k r z z' π π' ∧ y2 b ∈ lcSub k r z z' π π')
    (h3 : ∀ b, x3 b ∈ lcSub k r z z' π π' ∧ y3 b ∈ lcSub k r z z' π π')
    (h4 : ∀ b, x4 b ∈ lcSub k r z z' π π' ∧ y4 b ∈ lcSub k r z z' π π')
    (I1 : ∀ b, LevelSquareIntegrable μ i (x1 b) c1 ∧ LevelSquareIntegrable μ i (y1 b) c1) (I2 : ∀ b, LevelSquareIntegrable μ i (x2 b) c1 ∧ LevelSquareIntegrable μ i (y2 b) c1)
    (I3 : ∀ b, LevelSquareIntegrable μ i (x3 b) c1 ∧ LevelSquareIntegrable μ i (y3 b) c1) (I4 : ∀ b, LevelSquareIntegrable μ i (x4 b) c1 ∧ LevelSquareIntegrable μ i (y4 b) c1)
    (H : ∀ (c' : Cf r i) (g : Mt k r), hsSum x0 y0 (glue i c1 c') g =
      hsSum x1 y1 (glue i c1 c') g + c * hsSum x2 y2 (glue i c1 c') g + d * hsSum x3 y3 (glue i c1 c') g +
        d * hsSum x4 y4 (glue i c1 c') g) :
    form μ i x0 y0 c1 = form μ i x1 y1 c1 + c * form μ i x2 y2 c1 + d * form μ i x3 y3 c1 + d * form μ i x4 y4 c1 := by
  have hp : ∀ c' : Cf r i, ∑ b, pairAt μ (x0 b) (y0 b) (glue i c1 c') =
      ∑ b, pairAt μ (x1 b) (y1 b) (glue i c1 c') + c * ∑ b, pairAt μ (x2 b) (y2 b) (glue i c1 c') +
        d * ∑ b, pairAt μ (x3 b) (y3 b) (glue i c1 c') + d * ∑ b, pairAt μ (x4 b) (y4 b) (glue i c1 c') := by
    intro c'
    have J := fun (x y : Ix S → RadSp k r z z' π π') (h : ∀ b, x b ∈ lcSub k r z z' π π' ∧ y b ∈ lcSub k r z z' π π') =>
      hsSum_int μ hμ x y (fun b => (h b).1) (fun b => (h b).2) (glue i c1 c')
    rw [pairSum_eq μ hμ x0 y0 (fun b => (h0 b).1) (fun b => (h0 b).2),
      pairSum_eq μ hμ x1 y1 (fun b => (h1 b).1) (fun b => (h1 b).2),
      pairSum_eq μ hμ x2 y2 (fun b => (h2 b).1) (fun b => (h2 b).2),
      pairSum_eq μ hμ x3 y3 (fun b => (h3 b).1) (fun b => (h3 b).2),
      pairSum_eq μ hμ x4 y4 (fun b => (h4 b).1) (fun b => (h4 b).2),
      integral_congr_ae (Filter.Eventually.of_forall (H c'))]
    exact int4 _ _ _ _ c d (J x1 y1 h1) (J x2 y2 h2) (J x3 y3 h3) (J x4 y4 h4)
  have O := fun (x y : Ix S → RadSp k r z z' π π') (h : ∀ b, x b ∈ lcSub k r z z' π π' ∧ y b ∈ lcSub k r z z' π π')
      (I : ∀ b, LevelSquareIntegrable μ i (x b) c1 ∧ LevelSquareIntegrable μ i (y b) c1) =>
    formIntOuter_of_l2I μ hμ i x y (fun b => (h b).1) (fun b => (h b).2) c1 (fun b => (I b).1) (fun b => (I b).2)
  unfold form
  simp_rw [hp]
  have e : ∀ c' : Cf r i, ((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) *
      (∑ b, pairAt μ (x1 b) (y1 b) (glue i c1 c') + c * ∑ b, pairAt μ (x2 b) (y2 b) (glue i c1 c') +
        d * ∑ b, pairAt μ (x3 b) (y3 b) (glue i c1 c') + d * ∑ b, pairAt μ (x4 b) (y4 b) (glue i c1 c')) =
      ((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ∑ b, pairAt μ (x1 b) (y1 b) (glue i c1 c') +
        c * (((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ∑ b, pairAt μ (x2 b) (y2 b) (glue i c1 c')) +
        d * (((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ∑ b, pairAt μ (x3 b) (y3 b) (glue i c1 c')) +
        d * (((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ∑ b, pairAt μ (x4 b) (y4 b) (glue i c1 c')) := fun c' => by ring
  simp_rw [e]
  exact int4 _ _ _ _ c d (O x1 y1 h1 I1) (O x2 y2 h2 I2) (O x3 y3 h3 I3) (O x4 y4 h4 I4)
end Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
