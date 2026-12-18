-- Prove2me | solution 1 for GlobalTheory.LineForm.ddc_sub_of_isForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:36:45.212775+00:00
-- url     : https://prove2.me/submissions/91c5fccd-ba04-4c17-89af-5403c77b5b09

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineCurvature
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.LineForm
theorem _root_.solution (α β : A.Fld) (hα : A.IsForm α) (hβ : A.IsForm β) :
    A.IsForm (α - β) ∧ A.ddc (α - β) = A.ddc α - A.ddc β := by
  have C := (GlobalTheory.T.smoothForms_calculus_holomorphicAtlas M n A).2.1
  have e : α - β = α + (-1 : ℂ) • β := by rw [neg_one_smul, sub_eq_add_neg]
  have hβ' : A.IsForm ((-1 : ℂ) • β) := (C (-1) β β hβ hβ).2.2.1
  have hdα : A.IsForm (A.dbar α) := (C 0 α α hα hα).2.2.2.2.1
  have hdβ : A.IsForm (A.dbar β) := (C 0 β β hβ hβ).2.2.2.2.1
  have hdβ' : A.IsForm ((-1 : ℂ) • A.dbar β) := (C (-1) _ _ hdβ hdβ).2.2.1
  refine ⟨e ▸ (C 0 α _ hα hβ').1, ?_⟩
  rw [e, HolAtlas.ddc, HolAtlas.ddc, HolAtlas.ddc, (C 0 α _ hα hβ').2.2.2.2.2.2.1, (C (-1) β β hβ hβ).2.2.2.2.2.2.2.2,
    (C 0 _ _ hdα hdβ').2.2.2.2.2.1, (C (-1) _ _ hdβ hdβ).2.2.2.2.2.2.2.1, smul_add, smul_comm GlobalTheory.HermFrame.kappa (-1 : ℂ),
    neg_one_smul, sub_eq_add_neg]
end GlobalTheory.LineForm
