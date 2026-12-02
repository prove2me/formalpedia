-- Prove2me | solution 1 for GlobalTheory.FinalJoin.concl_of_inputs4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:05:36.741157+00:00
-- url     : https://prove2.me/submissions/bf936b7b-1877-434f-a286-8bbcc200326c

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_fd.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Theorems.hex_59.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_refined_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.NetNorms Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn
variable {D : D7}
namespace GlobalTheory.FinalJoin
theorem _root_.solution {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp)
    (Ch Ah Cq Aq C2 A2 CR CT : ℝ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j)
    (T nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (h : Inputs4 large₂ (X j h1 h2) K H Ch Ah Cq Aq C2 A2 CR CT S ka wL wF T nP nW h0 nus) :
    Concl (X j h1 h2) S ka wL wF T nus ((X j h1 h2).rk ka (B.Mlat j ka) * D.R.f * D.R.m * large₂.sc.b * large₂.de2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, G, Gc, PH, Prw, Pet, Pd, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    b14, b15, b16, b17, b18, -⟩ := h
  exact theorem_zero_of_refined_inputs large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus a1 a2 a3 a4 a5 a6 a7 a8 G Gc PH Prw
    Pet Pd b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
end GlobalTheory.FinalJoin
